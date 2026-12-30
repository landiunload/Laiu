@echo off
setlocal
py -3 -B "%~dp0checks\lia_server.py"
if errorlevel 1 pause
